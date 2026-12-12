"""Fetch versioned public proof source archives and verify them before installing any member."""
import hashlib
import json
import os
import re
import shutil
import tempfile
import urllib.error
import urllib.request
import zipfile
from pathlib import Path, PurePosixPath

ROOT = Path(__file__).resolve().parents[1]
LEAN = ROOT / "lean"
STATE = ROOT / ".replay"
REPO = "wugang6812/six-column-connect-four"


def manifest(name):
    def unique(pairs):
        result = dict(pairs)
        if len(result) != len(pairs):
            raise ValueError(f"Duplicate JSON key in {name}")
        return result

    return json.loads((ROOT / "certificates" / name).read_text(encoding="utf-8"), object_pairs_hook=unique)


def sha256(path):
    with path.open("rb") as stream:
        return hashlib.file_digest(stream, "sha256").hexdigest()


def _download_to(url, out, headers=None):
    req = urllib.request.Request(url)
    for key, value in (headers or {}).items():
        req.add_unredirected_header(key, value)
    with urllib.request.urlopen(req, timeout=180) as response:
        shutil.copyfileobj(response, out)


def _download_asset(release, name, out):
    url = f"https://github.com/{REPO}/releases/download/{release}/{name}"
    try:
        _download_to(url, out)
        return
    except urllib.error.HTTPError as err:
        token = os.environ.get("GITHUB_TOKEN") or os.environ.get("GH_TOKEN")
        if err.code != 404 or not token:
            raise
    # Authenticated fallback for private repositories or draft verification in CI.
    api_headers = {
        "Authorization": f"Bearer {token}",
        "Accept": "application/vnd.github+json",
        "X-GitHub-Api-Version": "2022-11-28",
    }
    req = urllib.request.Request(f"https://api.github.com/repos/{REPO}/releases/tags/{release}")
    for key, value in api_headers.items():
        req.add_unredirected_header(key, value)
    with urllib.request.urlopen(req, timeout=60) as resp:
        rel = json.loads(resp.read().decode("utf-8"))
    asset_url = next((a["url"] for a in rel.get("assets", []) if a["name"] == name), None)
    if not asset_url or not re.fullmatch(rf"https://api\.github\.com/repos/{REPO}/releases/assets/[0-9]+", asset_url):
        raise ValueError(f"Release {release} has no asset named {name}")
    _download_to(
        asset_url,
        out,
        headers={
            "Authorization": f"Bearer {token}",
            "Accept": "application/octet-stream",
            "X-GitHub-Api-Version": "2022-11-28",
        },
    )


def checked_archive(spec, release, offline):
    name = spec["name"]
    if not re.fullmatch(r"[A-Za-z0-9_.-]+\.zip", name) or not re.fullmatch(r"v[0-9]+\.[0-9]+\.[0-9]+", release):
        raise ValueError("Invalid release asset name or version")
    folder = offline if offline is not None else STATE / "downloads"
    dest = folder / name
    if not dest.exists() and offline is None:
        folder.mkdir(parents=True, exist_ok=True)
        temp = None
        try:
            with tempfile.NamedTemporaryFile(dir=folder, delete=False) as out:
                temp = Path(out.name)
                _download_asset(release, name, out)
            if temp.stat().st_size != spec["size"] or sha256(temp) != spec["sha256"]:
                raise ValueError(f"Downloaded archive failed verification: {name}")
            os.replace(temp, dest)
        finally:
            if temp is not None:
                temp.unlink(missing_ok=True)
    if not dest.is_file() or dest.stat().st_size != spec["size"] or sha256(dest) != spec["sha256"]:
        raise ValueError(f"Missing or mismatched archive: {dest}")
    return dest


def unpack(archive, target, members, suffix):
    """Only allow exact inventoried members, including their content hashes."""
    with zipfile.ZipFile(archive) as z:
        if len(z.namelist()) != len(members) or set(z.namelist()) != members.keys():
            raise ValueError(f"Archive member list mismatch: {archive.name}")
        for name, digest in members.items():
            rel = PurePosixPath(name)
            if not re.fullmatch(r"[A-Za-z0-9_]+(?:/[A-Za-z0-9_]+)*" + re.escape(suffix), name):
                raise ValueError(f"Invalid module path: {name}")
            dest = target.joinpath(*rel.parts)
            if not dest.resolve().is_relative_to(target.resolve()):
                raise ValueError(f"Destination outside module directory: {name}")
            data = z.read(name)
            if hashlib.sha256(data).hexdigest() != digest:
                raise ValueError(f"Archive member hash mismatch: {name}")
            if dest.exists():
                if sha256(dest) != digest:
                    raise ValueError(f"Modified local file: {dest}")
                continue
            dest.parent.mkdir(parents=True, exist_ok=True)
            with tempfile.NamedTemporaryFile(dir=dest.parent, delete=False) as out:
                tmp = Path(out.name)
                out.write(data)
            try:
                os.replace(tmp, dest)
            finally:
                tmp.unlink(missing_ok=True)


def verify_tracked_sources(files=None):
    files = manifest("modules.json") if files is None else files
    checked_count = 0
    for name, (digest, group) in files.items():
        if group is not None:
            continue
        p = LEAN / name
        if not p.is_file() or sha256(p) != digest:
            raise ValueError(f"Tracked source hash mismatch or missing: {name}")
        checked_count += 1
    return checked_count


def materialize_groups(groups, offline, files=None):
    files = manifest("modules.json") if files is None else files
    info = manifest("sources.json")
    for key in groups:
        spec = info["assets"][key]
        entries = {name: h for name, (h, group) in files.items() if group == key}
        if len(entries) != spec["members"]:
            raise ValueError(f"Invalid source count for {key}")
        unpack(checked_archive(spec, info["release"], offline), LEAN, entries, ".lean")
    return files


def sources(offline):
    files = manifest("modules.json")
    info = manifest("sources.json")
    materialize_groups(sorted(info["assets"]), offline, files=files)
    for name, (digest, _) in files.items():
        if sha256(LEAN / name) != digest:
            raise ValueError(f"Published source hash mismatch: {name}")
    return files

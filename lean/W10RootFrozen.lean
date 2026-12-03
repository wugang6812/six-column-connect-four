import W10RootExtData
import Generated.Witness22.Main
namespace PairLeaf180.AllEven.W10RootBindings
open SW AllEven PairLeaf180.W5
set_option maxRecDepth 48000
set_option maxHeartbeats 5000000
set_option Elab.async false
open PairLeaf180.AllEven.W10RootExtData
noncomputable abbrev frozen1 := (Generated.Witness22.nodes.lookup 9).get (by decide +kernel)
private theorem row1 : (Generated.Witness22.file Generated.Witness22.tables).nodes.lookup 9 = some frozen1 := rfl
private theorem original1 : GlobalWin false frozen1.rep := by
  intro fit d path
  apply IndexedHybridFile.soundC Generated.Witness22.checked extCertsSound_empty row1 (by rfl)
  simpa only [Rep.gBoard_pos] using gCone_to_swCone path
theorem from1 : GlobalWin false er1 := changeBoard original1 (by decide +kernel)
#print axioms from1
noncomputable abbrev frozen2 := (Generated.Witness22.nodes.lookup 10).get (by decide +kernel)
private theorem row2 : (Generated.Witness22.file Generated.Witness22.tables).nodes.lookup 10 = some frozen2 := rfl
private theorem original2 : GlobalWin false frozen2.rep := by
  intro fit d path
  apply IndexedHybridFile.soundC Generated.Witness22.checked extCertsSound_empty row2 (by rfl)
  simpa only [Rep.gBoard_pos] using gCone_to_swCone path
theorem from2 : GlobalWin false er2 := changeBoard original2 (by decide +kernel)
#print axioms from2
noncomputable abbrev frozen4 := (Generated.Witness22.nodes.lookup 33).get (by decide +kernel)
private theorem row4 : (Generated.Witness22.file Generated.Witness22.tables).nodes.lookup 33 = some frozen4 := rfl
private theorem original4 : GlobalWin false frozen4.rep := by
  intro fit d path
  apply IndexedHybridFile.soundC Generated.Witness22.checked extCertsSound_empty row4 (by rfl)
  simpa only [Rep.gBoard_pos] using gCone_to_swCone path
theorem from4 : GlobalWin false er4 := changeBoard original4 (by decide +kernel)
#print axioms from4
noncomputable abbrev frozen5 := (Generated.Witness22.nodes.lookup 39).get (by decide +kernel)
private theorem row5 : (Generated.Witness22.file Generated.Witness22.tables).nodes.lookup 39 = some frozen5 := rfl
private theorem original5 : GlobalWin false frozen5.rep := by
  intro fit d path
  apply IndexedHybridFile.soundC Generated.Witness22.checked extCertsSound_empty row5 (by rfl)
  simpa only [Rep.gBoard_pos] using gCone_to_swCone path
theorem from5 : GlobalWin false er5 := changeBoard original5 (by decide +kernel)
#print axioms from5
noncomputable abbrev frozen6 := (Generated.Witness22.nodes.lookup 49).get (by decide +kernel)
private theorem row6 : (Generated.Witness22.file Generated.Witness22.tables).nodes.lookup 49 = some frozen6 := rfl
private theorem original6 : GlobalWin true frozen6.rep := by
  intro fit d path
  apply IndexedHybridFile.soundC Generated.Witness22.checked extCertsSound_empty row6 (by rfl)
  simpa only [Rep.gBoard_pos] using gCone_to_swCone path
theorem from6 : GlobalWin true er6 := changeBoard original6 (by decide +kernel)
#print axioms from6
noncomputable abbrev frozen7 := (Generated.Witness22.nodes.lookup 143).get (by decide +kernel)
private theorem row7 : (Generated.Witness22.file Generated.Witness22.tables).nodes.lookup 143 = some frozen7 := rfl
private theorem original7 : GlobalWin false frozen7.rep := fun _ d path =>
  IndexedHybridFile.sound Generated.Witness22.checked extCertsSound_empty row7 (by rfl) d path
theorem from7 : GlobalWin false er7 := changeBoard original7 (by decide +kernel)
#print axioms from7
noncomputable abbrev frozen8 := (Generated.Witness22.nodes.lookup 104).get (by decide +kernel)
private theorem row8 : (Generated.Witness22.file Generated.Witness22.tables).nodes.lookup 104 = some frozen8 := rfl
private theorem original8 : GlobalWin false frozen8.rep := by
  intro fit d path
  apply IndexedHybridFile.soundC Generated.Witness22.checked extCertsSound_empty row8 (by rfl)
  simpa only [Rep.gBoard_pos] using gCone_to_swCone path
theorem from8 : GlobalWin false er8 := changeBoard original8 (by decide +kernel)
#print axioms from8
noncomputable abbrev frozen9 := (Generated.Witness22.nodes.lookup 144).get (by decide +kernel)
private theorem row9 : (Generated.Witness22.file Generated.Witness22.tables).nodes.lookup 144 = some frozen9 := rfl
private theorem original9 : GlobalWin false frozen9.rep := fun _ d path =>
  IndexedHybridFile.sound Generated.Witness22.checked extCertsSound_empty row9 (by rfl) d path
theorem from9 : GlobalWin false er9 := changeBoard original9 (by decide +kernel)
#print axioms from9
noncomputable abbrev frozen10 := (Generated.Witness22.nodes.lookup 145).get (by decide +kernel)
private theorem row10 : (Generated.Witness22.file Generated.Witness22.tables).nodes.lookup 145 = some frozen10 := rfl
private theorem original10 : GlobalWin false frozen10.rep := fun _ d path =>
  IndexedHybridFile.sound Generated.Witness22.checked extCertsSound_empty row10 (by rfl) d path
theorem from10 : GlobalWin false er10 := changeBoard original10 (by decide +kernel)
#print axioms from10
noncomputable abbrev frozen11 := (Generated.Witness22.nodes.lookup 346).get (by decide +kernel)
private theorem row11 : (Generated.Witness22.file Generated.Witness22.tables).nodes.lookup 346 = some frozen11 := rfl
private theorem original11 : GlobalWin false frozen11.rep := fun _ d path =>
  IndexedHybridFile.sound Generated.Witness22.checked extCertsSound_empty row11 (by rfl) d path
theorem from11 : GlobalWin false er11 := changeBoard original11 (by decide +kernel)
#print axioms from11
noncomputable abbrev frozen12 := (Generated.Witness22.nodes.lookup 344).get (by decide +kernel)
private theorem row12 : (Generated.Witness22.file Generated.Witness22.tables).nodes.lookup 344 = some frozen12 := rfl
private theorem original12 : GlobalWin false frozen12.rep := fun _ d path =>
  IndexedHybridFile.sound Generated.Witness22.checked extCertsSound_empty row12 (by rfl) d path
theorem from12 : GlobalWin false er12 := changeBoard original12 (by decide +kernel)
#print axioms from12
noncomputable abbrev frozen13 := (Generated.Witness22.nodes.lookup 352).get (by decide +kernel)
private theorem row13 : (Generated.Witness22.file Generated.Witness22.tables).nodes.lookup 352 = some frozen13 := rfl
private theorem original13 : GlobalWin false frozen13.rep := fun _ d path =>
  IndexedHybridFile.sound Generated.Witness22.checked extCertsSound_empty row13 (by rfl) d path
theorem from13 : GlobalWin false er13 := changeBoard original13 (by decide +kernel)
#print axioms from13
noncomputable abbrev frozen14 := (Generated.Witness22.nodes.lookup 350).get (by decide +kernel)
private theorem row14 : (Generated.Witness22.file Generated.Witness22.tables).nodes.lookup 350 = some frozen14 := rfl
private theorem original14 : GlobalWin false frozen14.rep := by
  intro fit d path
  apply IndexedHybridFile.soundC Generated.Witness22.checked extCertsSound_empty row14 (by rfl)
  simpa only [Rep.gBoard_pos] using gCone_to_swCone path
theorem from14 : GlobalWin false er14 := changeBoard original14 (by decide +kernel)
#print axioms from14
noncomputable abbrev frozen15 := (Generated.Witness22.nodes.lookup 358).get (by decide +kernel)
private theorem row15 : (Generated.Witness22.file Generated.Witness22.tables).nodes.lookup 358 = some frozen15 := rfl
private theorem original15 : GlobalWin false frozen15.rep := fun _ d path =>
  IndexedHybridFile.sound Generated.Witness22.checked extCertsSound_empty row15 (by rfl) d path
theorem from15 : GlobalWin false er15 := changeBoard original15 (by decide +kernel)
#print axioms from15
noncomputable abbrev frozen16 := (Generated.Witness22.nodes.lookup 356).get (by decide +kernel)
private theorem row16 : (Generated.Witness22.file Generated.Witness22.tables).nodes.lookup 356 = some frozen16 := rfl
private theorem original16 : GlobalWin false frozen16.rep := by
  intro fit d path
  apply IndexedHybridFile.soundC Generated.Witness22.checked extCertsSound_empty row16 (by rfl)
  simpa only [Rep.gBoard_pos] using gCone_to_swCone path
theorem from16 : GlobalWin false er16 := changeBoard original16 (by decide +kernel)
#print axioms from16
noncomputable abbrev frozen17 := (Generated.Witness22.nodes.lookup 513).get (by decide +kernel)
private theorem row17 : (Generated.Witness22.file Generated.Witness22.tables).nodes.lookup 513 = some frozen17 := rfl
private theorem original17 : GlobalWin true frozen17.rep := by
  intro fit d path
  apply IndexedHybridFile.soundC Generated.Witness22.checked extCertsSound_empty row17 (by rfl)
  simpa only [Rep.gBoard_pos] using gCone_to_swCone path
theorem from17 : GlobalWin true er17 := changeBoard original17 (by decide +kernel)
#print axioms from17
noncomputable abbrev frozen18 := (Generated.Witness22.nodes.lookup 695).get (by decide +kernel)
private theorem row18 : (Generated.Witness22.file Generated.Witness22.tables).nodes.lookup 695 = some frozen18 := rfl
private theorem original18 : GlobalWin false frozen18.rep := fun _ d path =>
  IndexedHybridFile.sound Generated.Witness22.checked extCertsSound_empty row18 (by rfl) d path
theorem from18 : GlobalWin false er18 := changeBoard original18 (by decide +kernel)
#print axioms from18
noncomputable abbrev frozen19 := (Generated.Witness22.nodes.lookup 1213).get (by decide +kernel)
private theorem row19 : (Generated.Witness22.file Generated.Witness22.tables).nodes.lookup 1213 = some frozen19 := rfl
private theorem original19 : GlobalWin false frozen19.rep := by
  intro fit d path
  apply IndexedHybridFile.soundC Generated.Witness22.checked extCertsSound_empty row19 (by rfl)
  simpa only [Rep.gBoard_pos] using gCone_to_swCone path
theorem from19 : GlobalWin false er19 := changeBoard original19 (by decide +kernel)
#print axioms from19
noncomputable abbrev frozen20 := (Generated.Witness22.nodes.lookup 713).get (by decide +kernel)
private theorem row20 : (Generated.Witness22.file Generated.Witness22.tables).nodes.lookup 713 = some frozen20 := rfl
private theorem original20 : GlobalWin false frozen20.rep := by
  intro fit d path
  apply IndexedHybridFile.soundC Generated.Witness22.checked extCertsSound_empty row20 (by rfl)
  simpa only [Rep.gBoard_pos] using gCone_to_swCone path
theorem from20 : GlobalWin false er20 := changeBoard original20 (by decide +kernel)
#print axioms from20
noncomputable abbrev frozen21 := (Generated.Witness22.nodes.lookup 730).get (by decide +kernel)
private theorem row21 : (Generated.Witness22.file Generated.Witness22.tables).nodes.lookup 730 = some frozen21 := rfl
private theorem original21 : GlobalWin false frozen21.rep := by
  intro fit d path
  apply IndexedHybridFile.soundC Generated.Witness22.checked extCertsSound_empty row21 (by rfl)
  simpa only [Rep.gBoard_pos] using gCone_to_swCone path
theorem from21 : GlobalWin false er21 := changeBoard original21 (by decide +kernel)
#print axioms from21
noncomputable abbrev frozen22 := (Generated.Witness22.nodes.lookup 940).get (by decide +kernel)
private theorem row22 : (Generated.Witness22.file Generated.Witness22.tables).nodes.lookup 940 = some frozen22 := rfl
private theorem original22 : GlobalWin true frozen22.rep := by
  intro fit d path
  apply IndexedHybridFile.soundC Generated.Witness22.checked extCertsSound_empty row22 (by rfl)
  simpa only [Rep.gBoard_pos] using gCone_to_swCone path
theorem from22 : GlobalWin true er22 := changeBoard original22 (by decide +kernel)
#print axioms from22
noncomputable abbrev frozen23 := (Generated.Witness22.nodes.lookup 1484).get (by decide +kernel)
private theorem row23 : (Generated.Witness22.file Generated.Witness22.tables).nodes.lookup 1484 = some frozen23 := rfl
private theorem original23 : GlobalWin true frozen23.rep := by
  intro fit d path
  apply IndexedHybridFile.soundC Generated.Witness22.checked extCertsSound_empty row23 (by rfl)
  simpa only [Rep.gBoard_pos] using gCone_to_swCone path
theorem from23 : GlobalWin true er23 := changeBoard original23 (by decide +kernel)
#print axioms from23
noncomputable abbrev frozen24 := (Generated.Witness22.nodes.lookup 1723).get (by decide +kernel)
private theorem row24 : (Generated.Witness22.file Generated.Witness22.tables).nodes.lookup 1723 = some frozen24 := rfl
private theorem original24 : GlobalWin false frozen24.rep := by
  intro fit d path
  apply IndexedHybridFile.soundC Generated.Witness22.checked extCertsSound_empty row24 (by rfl)
  simpa only [Rep.gBoard_pos] using gCone_to_swCone path
theorem from24 : GlobalWin false er24 := changeBoard original24 (by decide +kernel)
#print axioms from24
noncomputable abbrev frozen25 := (Generated.Witness22.nodes.lookup 1718).get (by decide +kernel)
private theorem row25 : (Generated.Witness22.file Generated.Witness22.tables).nodes.lookup 1718 = some frozen25 := rfl
private theorem original25 : GlobalWin false frozen25.rep := by
  intro fit d path
  apply IndexedHybridFile.soundC Generated.Witness22.checked extCertsSound_empty row25 (by rfl)
  simpa only [Rep.gBoard_pos] using gCone_to_swCone path
theorem from25 : GlobalWin false er25 := changeBoard original25 (by decide +kernel)
#print axioms from25
noncomputable abbrev frozen26 := (Generated.Witness22.nodes.lookup 1219).get (by decide +kernel)
private theorem row26 : (Generated.Witness22.file Generated.Witness22.tables).nodes.lookup 1219 = some frozen26 := rfl
private theorem original26 : GlobalWin false frozen26.rep := by
  intro fit d path
  apply IndexedHybridFile.soundC Generated.Witness22.checked extCertsSound_empty row26 (by rfl)
  simpa only [Rep.gBoard_pos] using gCone_to_swCone path
theorem from26 : GlobalWin false er26 := changeBoard original26 (by decide +kernel)
#print axioms from26
noncomputable abbrev frozen27 := (Generated.Witness22.nodes.lookup 2008).get (by decide +kernel)
private theorem row27 : (Generated.Witness22.file Generated.Witness22.tables).nodes.lookup 2008 = some frozen27 := rfl
private theorem original27 : GlobalWin true frozen27.rep := by
  intro fit d path
  apply IndexedHybridFile.soundC Generated.Witness22.checked extCertsSound_empty row27 (by rfl)
  simpa only [Rep.gBoard_pos] using gCone_to_swCone path
theorem from27 : GlobalWin true er27 := changeBoard original27 (by decide +kernel)
#print axioms from27
noncomputable abbrev frozen28 := (Generated.Witness22.nodes.lookup 2223).get (by decide +kernel)
private theorem row28 : (Generated.Witness22.file Generated.Witness22.tables).nodes.lookup 2223 = some frozen28 := rfl
private theorem original28 : GlobalWin false frozen28.rep := by
  intro fit d path
  apply IndexedHybridFile.soundC Generated.Witness22.checked extCertsSound_empty row28 (by rfl)
  simpa only [Rep.gBoard_pos] using gCone_to_swCone path
theorem from28 : GlobalWin false er28 := changeBoard original28 (by decide +kernel)
#print axioms from28
noncomputable abbrev frozen29 := (Generated.Witness22.nodes.lookup 1218).get (by decide +kernel)
private theorem row29 : (Generated.Witness22.file Generated.Witness22.tables).nodes.lookup 1218 = some frozen29 := rfl
private theorem original29 : GlobalWin false frozen29.rep := fun _ d path =>
  IndexedHybridFile.sound Generated.Witness22.checked extCertsSound_empty row29 (by rfl) d path
theorem from29 : GlobalWin false er29 := changeBoard original29 (by decide +kernel)
#print axioms from29
noncomputable abbrev frozen30 := (Generated.Witness22.nodes.lookup 691).get (by decide +kernel)
private theorem row30 : (Generated.Witness22.file Generated.Witness22.tables).nodes.lookup 691 = some frozen30 := rfl
private theorem original30 : GlobalWin false frozen30.rep := fun _ d path =>
  IndexedHybridFile.sound Generated.Witness22.checked extCertsSound_empty row30 (by rfl) d path
theorem from30 : GlobalWin false er30 := changeBoard original30 (by decide +kernel)
#print axioms from30
noncomputable abbrev frozen31 := (Generated.Witness22.nodes.lookup 1187).get (by decide +kernel)
private theorem row31 : (Generated.Witness22.file Generated.Witness22.tables).nodes.lookup 1187 = some frozen31 := rfl
private theorem original31 : GlobalWin false frozen31.rep := fun _ d path =>
  IndexedHybridFile.sound Generated.Witness22.checked extCertsSound_empty row31 (by rfl) d path
theorem from31 : GlobalWin false er31 := changeBoard original31 (by decide +kernel)
#print axioms from31
noncomputable abbrev frozen32 := (Generated.Witness22.nodes.lookup 10309).get (by decide +kernel)
private theorem row32 : (Generated.Witness22.file Generated.Witness22.tables).nodes.lookup 10309 = some frozen32 := rfl
private theorem original32 : GlobalWin false frozen32.rep := fun _ d path =>
  IndexedHybridFile.sound Generated.Witness22.checked extCertsSound_empty row32 (by rfl) d path
theorem from32 : GlobalWin false er32 := changeBoard original32 (by decide +kernel)
#print axioms from32
noncomputable abbrev frozen33 := (Generated.Witness22.nodes.lookup 11118).get (by decide +kernel)
private theorem row33 : (Generated.Witness22.file Generated.Witness22.tables).nodes.lookup 11118 = some frozen33 := rfl
private theorem original33 : GlobalWin false frozen33.rep := fun _ d path =>
  IndexedHybridFile.sound Generated.Witness22.checked extCertsSound_empty row33 (by rfl) d path
theorem from33 : GlobalWin false er33 := changeBoard original33 (by decide +kernel)
#print axioms from33
end PairLeaf180.AllEven.W10RootBindings

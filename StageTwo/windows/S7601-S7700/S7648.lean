import Direct300.Schedule

namespace Direct300.S7648

def slice : Slice := ⟨26439006799, 26442308249, 89040099389, 89051743340, 11643951⟩

theorem bounds : slice.Valid ∧ slice.pages = 206341 := by decide +kernel

def plan : Schedule 26439006799 26442308249 89040099389 89051743340 :=
  .leaf slice bounds.1

end Direct300.S7648

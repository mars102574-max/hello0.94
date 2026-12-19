import Direct300.Schedule

namespace Direct300.S5104

def slice : Slice := ⟨17971064792, 17974424775, 59417892100, 59429536051, 11643951⟩

theorem bounds : slice.Valid ∧ slice.pages = 209999 := by decide +kernel

def plan : Schedule 17971064792 17974424775 59417892100 59429536051 :=
  .leaf slice bounds.1

end Direct300.S5104

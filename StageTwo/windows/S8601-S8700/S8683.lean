import Direct300.Schedule

namespace Direct300.S8683

def slice : Slice := ⟨29846508406, 29849791895, 101091587024, 101103230975, 11643951⟩

theorem bounds : slice.Valid ∧ slice.pages = 205219 := by decide +kernel

def plan : Schedule 29846508406 29849791895 101091587024 101103230975 :=
  .leaf slice bounds.1

end Direct300.S8683

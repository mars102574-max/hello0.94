import Direct300.Schedule

namespace Direct300.S6653

def slice : Slice := ⟨23144380993, 23147702389, 77454369731, 77466013681, 11643950⟩

theorem bounds : slice.Valid ∧ slice.pages = 207588 := by decide +kernel

def plan : Schedule 23144380993 23147702389 77454369731 77466013681 :=
  .leaf slice bounds.1

end Direct300.S6653

import Direct300.Schedule

namespace Direct300.S4959

def slice : Slice := ⟨17483558715, 17486922947, 57729519436, 57741163387, 11643951⟩

theorem bounds : slice.Valid ∧ slice.pages = 210265 := by decide +kernel

def plan : Schedule 17483558715 17486922947 57729519436 57741163387 :=
  .leaf slice bounds.1

end Direct300.S4959

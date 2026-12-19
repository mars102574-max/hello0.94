import Direct300.Schedule

namespace Direct300.S7995

def slice : Slice := ⟨27583511064, 27586806212, 93080549836, 93092193781, 11643945⟩

theorem bounds : slice.Valid ∧ slice.pages = 205947 := by decide +kernel

def plan : Schedule 27583511064 27586806212 93080549836 93092193781 :=
  .leaf slice bounds.1

end Direct300.S7995

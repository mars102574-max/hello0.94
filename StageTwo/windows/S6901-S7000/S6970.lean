import Direct300.Schedule

namespace Direct300.S6970

def slice : Slice := ⟨24196197930, 24199512639, 81145501692, 81157145642, 11643950⟩

theorem bounds : slice.Valid ∧ slice.pages = 207170 := by decide +kernel

def plan : Schedule 24196197930 24199512639 81145501692 81157145642 :=
  .leaf slice bounds.1

end Direct300.S6970

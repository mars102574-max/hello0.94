import Direct300.Schedule

namespace Direct300.S0766

def slice : Slice := ⟨2950933745, 2954593869, 8908199235, 8919831207, 11631972⟩

theorem bounds : slice.Valid ∧ slice.pages = 228758 := by decide +kernel

def plan : Schedule 2950933745 2954593869 8908199235 8919831207 :=
  .leaf slice bounds.1

end Direct300.S0766

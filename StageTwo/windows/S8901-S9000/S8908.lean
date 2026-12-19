import Direct300.Schedule

namespace Direct300.S8908

def slice : Slice := ⟨30584888614, 30588168505, 103711475642, 103723119590, 11643948⟩

theorem bounds : slice.Valid ∧ slice.pages = 204994 := by decide +kernel

def plan : Schedule 30584888614 30588168505 103711475642 103723119590 :=
  .leaf slice bounds.1

end Direct300.S8908

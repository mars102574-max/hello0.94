import Direct300.Schedule

namespace Direct300.S8929

def slice : Slice := ⟨30653763028, 30657042589, 103955998579, 103967642529, 11643950⟩

theorem bounds : slice.Valid ∧ slice.pages = 204973 := by decide +kernel

def plan : Schedule 30653763028 30657042589 103955998579 103967642529 :=
  .leaf slice bounds.1

end Direct300.S8929

import Direct300.Schedule

namespace Direct300.S8942

def slice : Slice := ⟨30696396093, 30699675449, 104107369921, 104119013869, 11643948⟩

theorem bounds : slice.Valid ∧ slice.pages = 204960 := by decide +kernel

def plan : Schedule 30696396093 30699675449 104107369921 104119013869 :=
  .leaf slice bounds.1

end Direct300.S8942

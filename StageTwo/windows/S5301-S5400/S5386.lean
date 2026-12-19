import Direct300.Schedule

namespace Direct300.S5386

def slice : Slice := ⟨18917459162, 18920811245, 62701485833, 62713129783, 11643950⟩

theorem bounds : slice.Valid ∧ slice.pages = 209506 := by decide +kernel

def plan : Schedule 18917459162 18920811245 62701485833 62713129783 :=
  .leaf slice bounds.1

end Direct300.S5386

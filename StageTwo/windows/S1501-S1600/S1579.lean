import Direct300.Schedule

namespace Direct300.S1579

def slice : Slice := ⟨5872222348, 5875764564, 18370010863, 18381655871, 11645008⟩

theorem bounds : slice.Valid ∧ slice.pages = 221389 := by decide +kernel

def plan : Schedule 5872222348 5875764564 18370010863 18381655871 :=
  .leaf slice bounds.1

end Direct300.S1579

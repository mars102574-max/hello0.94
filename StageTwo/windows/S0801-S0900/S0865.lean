import Direct300.Schedule

namespace Direct300.S0865

def slice : Slice := ⟨3312232145, 3315871232, 10059764226, 10071396197, 11631971⟩

theorem bounds : slice.Valid ∧ slice.pages = 227443 := by decide +kernel

def plan : Schedule 3312232145 3315871232 10059764226 10071396197 :=
  .leaf slice bounds.1

end Direct300.S0865

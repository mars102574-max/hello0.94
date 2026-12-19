import Direct300.Schedule

namespace Direct300.S5799

def slice : Slice := ⟨20299615885, 20302957173, 67510436938, 67522080886, 11643948⟩

theorem bounds : slice.Valid ∧ slice.pages = 208831 := by decide +kernel

def plan : Schedule 20299615885 20302957173 67510436938 67522080886 :=
  .leaf slice bounds.1

end Direct300.S5799

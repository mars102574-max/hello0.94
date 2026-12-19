import Direct300.Schedule

namespace Direct300.S4548

def slice : Slice := ⟨16098260264, 16101637313, 52943856231, 52955500179, 11643948⟩

theorem bounds : slice.Valid ∧ slice.pages = 211066 := by decide +kernel

def plan : Schedule 16098260264 16101637313 52943856231 52955500179 :=
  .leaf slice bounds.1

end Direct300.S4548

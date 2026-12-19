import Direct300.Schedule

namespace Direct300.S0156

def slice : Slice := ⟨650167499, 654132725, 1806183393, 1817831907, 11648514⟩

theorem bounds : slice.Valid ∧ slice.pages = 247827 := by decide +kernel

def plan : Schedule 650167499 654132725 1806183393 1817831907 :=
  .leaf slice bounds.1

end Direct300.S0156

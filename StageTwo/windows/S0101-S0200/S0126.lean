import Direct300.Schedule

namespace Direct300.S0126

def slice : Slice := ⟨530554561, 534563790, 1456727986, 1468376501, 11648515⟩

theorem bounds : slice.Valid ∧ slice.pages = 250577 := by decide +kernel

def plan : Schedule 530554561 534563790 1456727986 1468376501 :=
  .leaf slice bounds.1

end Direct300.S0126

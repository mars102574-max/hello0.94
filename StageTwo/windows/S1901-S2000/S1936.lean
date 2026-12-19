import Direct300.Schedule

namespace Direct300.S1936

def slice : Slice := ⟨7130705467, 7134214705, 22527279228, 22538924239, 11645011⟩

theorem bounds : slice.Valid ∧ slice.pages = 219328 := by decide +kernel

def plan : Schedule 7130705467 7134214705 22527279228 22538924239 :=
  .leaf slice bounds.1

end Direct300.S1936

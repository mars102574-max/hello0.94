import Direct300.Schedule

namespace Direct300.S0921

def slice : Slice := ⟨3515721522, 3519349843, 10711154526, 10722786495, 11631969⟩

theorem bounds : slice.Valid ∧ slice.pages = 226771 := by decide +kernel

def plan : Schedule 3515721522 3519349843 10711154526 10722786495 :=
  .leaf slice bounds.1

end Direct300.S0921

import Direct300.Schedule

namespace Direct300.S1806

def slice : Slice := ⟨6673781620, 6677302035, 21013428003, 21025073010, 11645007⟩

theorem bounds : slice.Valid ∧ slice.pages = 220026 := by decide +kernel

def plan : Schedule 6673781620 6677302035 21013428003 21025073010 :=
  .leaf slice bounds.1

end Direct300.S1806

import Direct300.Schedule

namespace Direct300.S1524

def slice : Slice := ⟨5677239115, 5680787129, 17729535346, 17741180353, 11645007⟩

theorem bounds : slice.Valid ∧ slice.pages = 221751 := by decide +kernel

def plan : Schedule 5677239115 5680787129 17729535346 17741180353 :=
  .leaf slice bounds.1

end Direct300.S1524

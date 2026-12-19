import Direct300.Schedule

namespace Direct300.S0878

def slice : Slice := ⟨3359524836, 3363161358, 10210979832, 10222611803, 11631971⟩

theorem bounds : slice.Valid ∧ slice.pages = 227283 := by decide +kernel

def plan : Schedule 3359524836 3363161358 10210979832 10222611803 :=
  .leaf slice bounds.1

end Direct300.S0878

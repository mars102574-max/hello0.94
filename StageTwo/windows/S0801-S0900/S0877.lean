import Direct300.Schedule

namespace Direct300.S0877

def slice : Slice := ⟨3355888119, 3359524836, 10199347864, 10210979832, 11631968⟩

theorem bounds : slice.Valid ∧ slice.pages = 227295 := by decide +kernel

def plan : Schedule 3355888119 3359524836 10199347864 10210979832 :=
  .leaf slice bounds.1

end Direct300.S0877

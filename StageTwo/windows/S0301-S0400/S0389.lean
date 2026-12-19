import Direct300.Schedule

namespace Direct300.S0389

def slice : Slice := ⟨1550753116, 1554544179, 4522578832, 4534239100, 11660268⟩

theorem bounds : slice.Valid ∧ slice.pages = 236942 := by decide +kernel

def plan : Schedule 1550753116 1554544179 4522578832 4534239100 :=
  .leaf slice bounds.1

end Direct300.S0389

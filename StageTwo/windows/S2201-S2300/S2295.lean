import Direct300.Schedule

namespace Direct300.S2295

def slice : Slice := ⟨8385526930, 8389009101, 26707837615, 26719482621, 11645006⟩

theorem bounds : slice.Valid ∧ slice.pages = 217636 := by decide +kernel

def plan : Schedule 8385526930 8389009101 26707837615 26719482621 :=
  .leaf slice bounds.1

end Direct300.S2295

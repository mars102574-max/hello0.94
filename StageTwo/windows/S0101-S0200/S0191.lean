import Direct300.Schedule

namespace Direct300.S0191

def slice : Slice := ⟨788229910, 792154313, 2213881369, 2225529880, 11648511⟩

theorem bounds : slice.Valid ∧ slice.pages = 245276 := by decide +kernel

def plan : Schedule 788229910 792154313 2213881369 2225529880 :=
  .leaf slice bounds.1

end Direct300.S0191

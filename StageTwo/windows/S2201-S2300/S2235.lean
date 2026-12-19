import Direct300.Schedule

namespace Direct300.S2235

def slice : Slice := ⟨8176469497, 8179955857, 26009137047, 26020782058, 11645011⟩

theorem bounds : slice.Valid ∧ slice.pages = 217898 := by decide +kernel

def plan : Schedule 8176469497 8179955857 26009137047 26020782058 :=
  .leaf slice bounds.1

end Direct300.S2235

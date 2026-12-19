import Direct300.Schedule

namespace Direct300.S1302

def slice : Slice := ⟨4886766039, 4890340030, 15144343251, 15155988262, 11645011⟩

theorem bounds : slice.Valid ∧ slice.pages = 223375 := by decide +kernel

def plan : Schedule 4886766039 4890340030 15144343251 15155988262 :=
  .leaf slice bounds.1

end Direct300.S1302

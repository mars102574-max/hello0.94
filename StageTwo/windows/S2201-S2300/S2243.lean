import Direct300.Schedule

namespace Direct300.S2243

def slice : Slice := ⟨8204358394, 8207844189, 26102297121, 26113942133, 11645012⟩

theorem bounds : slice.Valid ∧ slice.pages = 217863 := by decide +kernel

def plan : Schedule 8204358394 8207844189 26102297121 26113942133 :=
  .leaf slice bounds.1

end Direct300.S2243

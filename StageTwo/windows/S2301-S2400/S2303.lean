import Direct300.Schedule

namespace Direct300.S2303

def slice : Slice := ⟨8413382379, 8416864001, 26800997688, 26812642697, 11645009⟩

theorem bounds : slice.Valid ∧ slice.pages = 217602 := by decide +kernel

def plan : Schedule 8413382379 8416864001 26800997688 26812642697 :=
  .leaf slice bounds.1

end Direct300.S2303

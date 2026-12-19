import Direct300.Schedule

namespace Direct300.S2614

def slice : Slice := ⟨9493013938, 9496475676, 30422595623, 30434240628, 11645005⟩

theorem bounds : slice.Valid ∧ slice.pages = 216359 := by decide +kernel

def plan : Schedule 9493013938 9496475676 30422595623 30434240628 :=
  .leaf slice bounds.1

end Direct300.S2614

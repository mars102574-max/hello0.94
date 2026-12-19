import Direct300.Schedule

namespace Direct300.S2406

def slice : Slice := ⟨8771635102, 8775109831, 28000433660, 28012078669, 11645009⟩

theorem bounds : slice.Valid ∧ slice.pages = 217171 := by decide +kernel

def plan : Schedule 8771635102 8775109831 28000433660 28012078669 :=
  .leaf slice bounds.1

end Direct300.S2406

import Direct300.Schedule

namespace Direct300.S1185

def slice : Slice := ⟨4467733911, 4471319595, 13781994506, 13793626475, 11631969⟩

theorem bounds : slice.Valid ∧ slice.pages = 224106 := by decide +kernel

def plan : Schedule 4467733911 4471319595 13781994506 13793626475 :=
  .leaf slice bounds.1

end Direct300.S1185

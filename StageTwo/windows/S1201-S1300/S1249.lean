import Direct300.Schedule

namespace Direct300.S1249

def slice : Slice := ⟨4697159111, 4700740021, 14527157750, 14538802761, 11645011⟩

theorem bounds : slice.Valid ∧ slice.pages = 223807 := by decide +kernel

def plan : Schedule 4697159111 4700740021 14527157750 14538802761 :=
  .leaf slice bounds.1

end Direct300.S1249

import Direct300.Schedule

namespace Direct300.S0954

def slice : Slice := ⟨3635359264, 3638981571, 11095009525, 11106641495, 11631970⟩

theorem bounds : slice.Valid ∧ slice.pages = 226395 := by decide +kernel

def plan : Schedule 3635359264 3638981571 11095009525 11106641495 :=
  .leaf slice bounds.1

end Direct300.S0954

import Direct300.Schedule

namespace Direct300.S1334

def slice : Slice := ⟨5001070979, 5004640939, 15516983552, 15528628561, 11645009⟩

theorem bounds : slice.Valid ∧ slice.pages = 223123 := by decide +kernel

def plan : Schedule 5001070979 5004640939 15516983552 15528628561 :=
  .leaf slice bounds.1

end Direct300.S1334

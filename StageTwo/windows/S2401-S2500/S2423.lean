import Direct300.Schedule

namespace Direct300.S2423

def slice : Slice := ⟨8830696630, 8834170252, 28198398820, 28210043829, 11645009⟩

theorem bounds : slice.Valid ∧ slice.pages = 217102 := by decide +kernel

def plan : Schedule 8830696630 8834170252 28198398820 28210043829 :=
  .leaf slice bounds.1

end Direct300.S2423

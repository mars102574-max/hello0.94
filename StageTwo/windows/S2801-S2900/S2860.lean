import Direct300.Schedule

namespace Direct300.S2860

def slice : Slice := ⟨10342860654, 10346308409, 33287267941, 33298912950, 11645009⟩

theorem bounds : slice.Valid ∧ slice.pages = 215485 := by decide +kernel

def plan : Schedule 10342860654 10346308409 33287267941 33298912950 :=
  .leaf slice bounds.1

end Direct300.S2860

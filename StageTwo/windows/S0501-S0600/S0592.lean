import Direct300.Schedule

namespace Direct300.S0592

def slice : Slice := ⟨2310286164, 2313991672, 6884236523, 6895868492, 11631969⟩

theorem bounds : slice.Valid ∧ slice.pages = 231595 := by decide +kernel

def plan : Schedule 2310286164 2313991672 6884236523 6895868492 :=
  .leaf slice bounds.1

end Direct300.S0592

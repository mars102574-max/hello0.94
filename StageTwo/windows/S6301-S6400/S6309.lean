import Direct300.Schedule

namespace Direct300.S6309

def slice : Slice := ⟨22000512155, 22003841211, 73448851134, 73460495084, 11643950⟩

theorem bounds : slice.Valid ∧ slice.pages = 208066 := by decide +kernel

def plan : Schedule 22000512155 22003841211 73448851134 73460495084 :=
  .leaf slice bounds.1

end Direct300.S6309

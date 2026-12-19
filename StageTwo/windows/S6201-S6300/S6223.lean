import Direct300.Schedule

namespace Direct300.S6223

def slice : Slice := ⟨21714127197, 21717458239, 72447471486, 72459115437, 11643951⟩

theorem bounds : slice.Valid ∧ slice.pages = 208191 := by decide +kernel

def plan : Schedule 21714127197 21717458239 72447471486 72459115437 :=
  .leaf slice bounds.1

end Direct300.S6223

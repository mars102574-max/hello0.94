import Direct300.Schedule

namespace Direct300.S4152

def slice : Slice := ⟨14758225866, 14761616824, 48332620124, 48344265130, 11645006⟩

theorem bounds : slice.Valid ∧ slice.pages = 211935 := by decide +kernel

def plan : Schedule 14758225866 14761616824 48332620124 48344265130 :=
  .leaf slice bounds.1

end Direct300.S4152

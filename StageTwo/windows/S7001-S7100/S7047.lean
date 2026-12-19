import Direct300.Schedule

namespace Direct300.S7047

def slice : Slice := ⟨24451370517, 24454683651, 82042085796, 82053729747, 11643951⟩

theorem bounds : slice.Valid ∧ slice.pages = 207071 := by decide +kernel

def plan : Schedule 24451370517 24454683651 82042085796 82053729747 :=
  .leaf slice bounds.1

end Direct300.S7047

import Direct300.Schedule

namespace Direct300.S0055

def slice : Slice := ⟨241593158, 245798635, 633087241, 644782674, 11695433⟩

theorem bounds : slice.Valid ∧ slice.pages = 262843 := by decide +kernel

def plan : Schedule 241593158 245798635 633087241 644782674 :=
  .leaf slice bounds.1

end Direct300.S0055

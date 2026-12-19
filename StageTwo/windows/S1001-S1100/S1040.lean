import Direct300.Schedule

namespace Direct300.S1040

def slice : Slice := ⟨3946244524, 3949852167, 12095358911, 12106990883, 11631972⟩

theorem bounds : slice.Valid ∧ slice.pages = 225478 := by decide +kernel

def plan : Schedule 3946244524 3949852167 12095358911 12106990883 :=
  .leaf slice bounds.1

end Direct300.S1040

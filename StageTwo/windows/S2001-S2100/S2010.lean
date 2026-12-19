import Direct300.Schedule

namespace Direct300.S2010

def slice : Slice := ⟨7390168372, 7393671605, 23389009927, 23400654934, 11645007⟩

theorem bounds : slice.Valid ∧ slice.pages = 218953 := by decide +kernel

def plan : Schedule 7390168372 7393671605 23389009927 23400654934 :=
  .leaf slice bounds.1

end Direct300.S2010

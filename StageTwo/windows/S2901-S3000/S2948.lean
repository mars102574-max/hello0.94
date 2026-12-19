import Direct300.Schedule

namespace Direct300.S2948

def slice : Slice := ⟨10646058107, 10649501175, 34312028770, 34323673778, 11645008⟩

theorem bounds : slice.Valid ∧ slice.pages = 215192 := by decide +kernel

def plan : Schedule 10646058107 10649501175 34312028770 34323673778 :=
  .leaf slice bounds.1

end Direct300.S2948

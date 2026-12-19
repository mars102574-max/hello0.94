import Direct300.Schedule

namespace Direct300.S5407

def slice : Slice := ⟨18987847193, 18991198706, 62946008771, 62957652722, 11643951⟩

theorem bounds : slice.Valid ∧ slice.pages = 209470 := by decide +kernel

def plan : Schedule 18987847193 18991198706 62946008771 62957652722 :=
  .leaf slice bounds.1

end Direct300.S5407

import Direct300.Schedule

namespace Direct300.S1805

def slice : Slice := ⟨6670261115, 6673781620, 21001782994, 21013428003, 11645009⟩

theorem bounds : slice.Valid ∧ slice.pages = 220032 := by decide +kernel

def plan : Schedule 6670261115 6673781620 21001782994 21013428003 :=
  .leaf slice bounds.1

end Direct300.S1805

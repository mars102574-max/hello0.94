import Direct300.Schedule

namespace Direct300.S2427

def slice : Slice := ⟨8844590730, 8848064093, 28244978858, 28256623867, 11645009⟩

theorem bounds : slice.Valid ∧ slice.pages = 217086 := by decide +kernel

def plan : Schedule 8844590730 8848064093 28244978858 28256623867 :=
  .leaf slice bounds.1

end Direct300.S2427

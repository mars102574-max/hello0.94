import Direct300.Schedule

namespace Direct300.S2274

def slice : Slice := ⟨8312385377, 8315869000, 26463292416, 26474937423, 11645007⟩

theorem bounds : slice.Valid ∧ slice.pages = 217727 := by decide +kernel

def plan : Schedule 8312385377 8315869000 26463292416 26474937423 :=
  .leaf slice bounds.1

end Direct300.S2274

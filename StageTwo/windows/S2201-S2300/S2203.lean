import Direct300.Schedule

namespace Direct300.S2203

def slice : Slice := ⟨8064868395, 8068357039, 25636496746, 25648141757, 11645011⟩

theorem bounds : slice.Valid ∧ slice.pages = 218041 := by decide +kernel

def plan : Schedule 8064868395 8068357039 25636496746 25648141757 :=
  .leaf slice bounds.1

end Direct300.S2203

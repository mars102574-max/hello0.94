import Direct300.Schedule

namespace Direct300.S4189

def slice : Slice := ⟨14883667376, 14887057005, 48763485472, 48775130479, 11645007⟩

theorem bounds : slice.Valid ∧ slice.pages = 211852 := by decide +kernel

def plan : Schedule 14883667376 14887057005 48763485472 48775130479 :=
  .leaf slice bounds.1

end Direct300.S4189

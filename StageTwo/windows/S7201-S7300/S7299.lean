import Direct300.Schedule

namespace Direct300.S7299

def slice : Slice := ⟨25285645450, 25288953558, 84976361047, 84988004996, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 206757 := by decide +kernel

def plan : Schedule 25285645450 25288953558 84976361047 84988004996 :=
  .leaf slice bounds.1

end Direct300.S7299

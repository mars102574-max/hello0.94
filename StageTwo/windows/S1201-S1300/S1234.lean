import Direct300.Schedule

namespace Direct300.S1234

def slice : Slice := ⟨4643429367, 4647012293, 14352482610, 14364127618, 11645008⟩

theorem bounds : slice.Valid ∧ slice.pages = 223933 := by decide +kernel

def plan : Schedule 4643429367 4647012293 14352482610 14364127618 :=
  .leaf slice bounds.1

end Direct300.S1234

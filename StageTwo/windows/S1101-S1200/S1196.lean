import Direct300.Schedule

namespace Direct300.S1196

def slice : Slice := ⟨4507176735, 4510764892, 13909972252, 13921617260, 11645008⟩

theorem bounds : slice.Valid ∧ slice.pages = 224260 := by decide +kernel

def plan : Schedule 4507176735 4510764892 13909972252 13921617260 :=
  .leaf slice bounds.1

end Direct300.S1196

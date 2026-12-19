import Direct300.Schedule

namespace Direct300.S7181

def slice : Slice := ⟨24895150517, 24898460954, 83602375017, 83614018965, 11643948⟩

theorem bounds : slice.Valid ∧ slice.pages = 206903 := by decide +kernel

def plan : Schedule 24895150517 24898460954 83602375017 83614018965 :=
  .leaf slice bounds.1

end Direct300.S7181

import Direct300.Schedule

namespace Direct300.S0843

def slice : Slice := ⟨3232121412, 3235764938, 9803860897, 9815492867, 11631970⟩

theorem bounds : slice.Valid ∧ slice.pages = 227721 := by decide +kernel

def plan : Schedule 3232121412 3235764938 9803860897 9815492867 :=
  .leaf slice bounds.1

end Direct300.S0843

package main

import (
	"os"

	"example.com/defensive/task16745/gate"
)

func main() {
	os.Exit(gate.Run(os.Args[1:], os.Stdout, os.Stderr))
}

// The three-layer orbit balls are saturated: four-letter entry, pair tail at most 49.
#define main replayFivePools
#include "d1_five_pool.cpp"
#undef main
int main(int argc,char**argv){
    if(argc!=3 || std::string(argv[1])!="4" || std::string(argv[2])!="2")
        throw std::runtime_error("expected 4 2");
    START=4;
    TAIL=49;
    return replayFivePools(argc,argv);
}
